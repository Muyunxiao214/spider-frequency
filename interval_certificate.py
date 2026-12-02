"""Exact interval and finite checks for the distinct-score theorem."""

from dataclasses import dataclass
from math import gcd, isqrt


SCALE = 10**220
Q = 990012489616491554877565887141756179372989931837


def ceil_div(a, b):
    return -(-a // b)


@dataclass(frozen=True)
class Interval:
    low: int
    high: int

    @staticmethod
    def integer(value):
        return Interval(value * SCALE, value * SCALE)

    def __add__(self, other):
        return Interval(self.low + other.low, self.high + other.high)

    def __neg__(self):
        return Interval(-self.high, -self.low)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        products = (
            self.low * other.low,
            self.low * other.high,
            self.high * other.low,
            self.high * other.high,
        )
        return Interval(min(products) // SCALE, ceil_div(max(products), SCALE))

    def square(self):
        low = 0 if self.low <= 0 <= self.high else min(self.low**2, self.high**2)
        high = max(self.low**2, self.high**2)
        return Interval(low // SCALE, ceil_div(high, SCALE))

    def reciprocal(self):
        assert self.low > 0
        return Interval(SCALE**2 // self.high, ceil_div(SCALE**2, self.low))

    def sqrt(self):
        assert self.low >= 0
        return Interval(isqrt(self.low * SCALE), isqrt(self.high * SCALE) + 1)


@dataclass(frozen=True)
class ComplexBox:
    real: Interval
    imag: Interval

    @staticmethod
    def integer(value):
        return ComplexBox(Interval.integer(value), Interval.integer(0))

    def __add__(self, other):
        return ComplexBox(self.real + other.real, self.imag + other.imag)

    def __sub__(self, other):
        return ComplexBox(self.real - other.real, self.imag - other.imag)

    def __mul__(self, other):
        return ComplexBox(
            self.real * other.real - self.imag * other.imag,
            self.real * other.imag + self.imag * other.real,
        )

    def abs_square(self):
        return self.real.square() + self.imag.square()

    def conj(self):
        return ComplexBox(self.real, -self.imag)

    def __truediv__(self, other):
        reciprocal = other.abs_square().reciprocal()
        return self * ComplexBox(other.real * reciprocal, -(other.imag * reciprocal))

    def power(self, exponent):
        result = ComplexBox.integer(1)
        base = self
        while exponent:
            if exponent & 1:
                result = result * base
            exponent //= 2
            if exponent:
                base = base * base
        return result


def isolate_real_root():
    def scaled_polynomial(x):
        return x**3 - 2 * SCALE * x**2 + SCALE**2 * x - SCALE**3

    lower = 7 * SCALE // 4
    upper = 9 * SCALE // 5
    assert scaled_polynomial(lower) < 0 < scaled_polynomial(upper)
    while upper - lower > 1:
        midpoint = (lower + upper) // 2
        if scaled_polynomial(midpoint) < 0:
            lower = midpoint
        else:
            upper = midpoint
    return Interval(lower, upper)


def check_power_bounds():
    real_root = isolate_real_root()
    real_part = (Interval.integer(2) - real_root) * Interval.integer(2).reciprocal()
    imag_part = (real_root.reciprocal() - real_part.square()).sqrt()
    alpha = ComplexBox(real_root, Interval.integer(0))
    beta = ComplexBox(real_part, imag_part)
    gamma = beta.conj()
    one = ComplexBox.integer(1)

    def kappa(root):
        return ComplexBox.integer(-7) + ComplexBox.integer(6) * root - root * root

    u = beta / gamma
    eta = kappa(gamma) / kappa(beta)
    assert (u.power(Q) - one).abs_square().high * 10**96 < SCALE
    assert (eta.power(Q) - one).abs_square().low * 10**4 > SCALE
    root_ratio = beta / alpha
    root_power = one
    for difference in range(1, 250):
        root_power = root_power * root_ratio
        eta_difference = eta * ((one - root_power) / (one - root_power.conj()))
        assert (eta_difference.power(Q) - one).abs_square().low * 10**4 > SCALE, difference
    assert 1000 * 120 * Q * 4**250 < 7**250


def check_remaining_indices():
    seen = set()
    x, y, z = 1, 0, 0
    for index in range(250):
        if index >= 2:
            denominator, numerator = 5 * x + 2 * z, 2 * y - x
            common = gcd(denominator, numerator)
            assert denominator > 0
            key = denominator // common, numerator // common
            assert key not in seen, index
            seen.add(key)
        x, y, z = x + y, y + z, x
    assert len(seen) == 248


if __name__ == "__main__":
    check_power_bounds()
    check_remaining_indices()
    print("Exact integer interval and power bounds verified for 249 gaps.")
    print("All 248 score fractions for indices 2 through 249 are distinct.")
