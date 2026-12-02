"""Build the pinned Baker–Wüstholz proof and verify the spider theorem in Lean."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
from zipfile import ZipFile


PROJECT = Path(__file__).resolve().parent
PORT = PROJECT / "BakerWustholz"
UPSTREAM_DIR = "bakerWustholz_linearForms_logs"
PROOF_SOURCE = PORT / "ported-896822d.zip"
SOURCE_SHA256 = "dc88aed90a356bc0e2e16cc9068a716a5d32cbf6adf89d5edb4c69c3c4b123aa"
SUPPORT_FILES = ("ChallengeDeps.lean", "PortCompat.lean")


def verify_source(proof, source):
    for filename in source.namelist():
        if filename.startswith(f"{UPSTREAM_DIR}/"):
            relative = Path(filename).relative_to(UPSTREAM_DIR)
            if (proof / relative).read_bytes() != source.read(filename):
                raise SystemExit(f"Baker–Wüstholz source differs from the archive: {relative}")
    for filename in SUPPORT_FILES:
        if (proof / filename).read_bytes() != (PORT / filename).read_bytes():
            raise SystemExit(f"Baker–Wüstholz support file differs from the recorded source: {filename}")


def prepare_proof(source):
    unpacked = PROJECT / ".lake" / f"baker-wustholz-{SOURCE_SHA256[:12]}"
    for filename in source.namelist():
        if not (unpacked / filename).is_file():
            source.extract(filename, unpacked)
    proof = unpacked / UPSTREAM_DIR
    for filename in SUPPORT_FILES:
        (proof / filename).write_bytes((PORT / filename).read_bytes())
    (proof / "lean-toolchain").write_bytes((PROJECT / "lean-toolchain").read_bytes())
    packages = Path(os.path.relpath(PROJECT / ".lake" / "packages", proof)).as_posix()
    config = (PORT / "lakefile.toml").read_text(encoding="utf-8")
    (proof / "lakefile.toml").write_text(f'packagesDir = "{packages}"\n{config}', encoding="utf-8")
    manifest = json.loads((PROJECT / "lake-manifest.json").read_text(encoding="utf-8"))
    manifest.update(name="«bw-port-audit»", packagesDir=packages)
    (proof / "lake-manifest.json").write_text(json.dumps(manifest, ensure_ascii=False), encoding="utf-8")
    return proof


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake", help="Lake executable for the pinned Lean toolchain")
    parser.add_argument("--reuse-baker-proof", type=Path, help="Existing checkout of the same patched proof")
    args = parser.parse_args()
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.setdefault("LEAN_NUM_THREADS", "2")

    def lake(cwd, *command):
        subprocess.run([args.lake, *command], cwd=cwd, env=env, check=True)

    if hashlib.sha256(PROOF_SOURCE.read_bytes()).hexdigest() != SOURCE_SHA256:
        raise SystemExit(f"Baker–Wüstholz source archive checksum mismatch: {PROOF_SOURCE}")
    with ZipFile(PROOF_SOURCE) as source:
        proof = args.reuse_baker_proof.resolve() if args.reuse_baker_proof else prepare_proof(source)
        verify_source(proof, source)
    root_manifest = json.loads((PROJECT / "lake-manifest.json").read_text(encoding="utf-8"))
    proof_manifest = json.loads((proof / "lake-manifest.json").read_text(encoding="utf-8"))
    if root_manifest["packages"] != proof_manifest["packages"]:
        raise SystemExit("The two Lake manifests must pin the same dependency revisions.")
    if (proof / "lean-toolchain").read_bytes().strip() != (PROJECT / "lean-toolchain").read_bytes().strip():
        raise SystemExit("The two projects must use the same Lean toolchain.")

    if not (PROJECT / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
        lake(PROJECT, "exe", "cache", "get")
    lake(PROJECT, "build")
    lake(proof, "build", "+Submission")

    audit_lib = PROJECT / ".lake" / "end-to-end"
    audit_lib.mkdir(parents=True, exist_ok=True)
    env["LEAN_PATH"] = os.pathsep.join(map(str, (audit_lib, proof / ".lake/build/lib/lean")))
    lake(PROJECT, "env", "lean", "-o", audit_lib / "SpiderAdapter.olean", "SpiderAdapter.lean")
    lake(PROJECT, "env", "lean", "VerifySpiderFrequencyEndToEnd.lean")


if __name__ == "__main__":
    try:
        main()
    except (OSError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
