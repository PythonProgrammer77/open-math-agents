"""Verify all real cyclotomic norms required by the 20-regular obstruction.

Method 1 uses the determinant of 11I plus the adjacency matrix of a cycle.
Method 2 constructs each cyclotomic polynomial and then its real trace
polynomial, starting from X^d - 1 using monic integer division.
"""
from math import isqrt


def determinant_norms(bound):
    lucas = [2, 11]
    for d in range(2, bound + 1):
        lucas.append(11 * lucas[-1] - lucas[-2])
    primitive = {}
    for d in range(1, bound + 1):
        value = lucas[d] - 2 * (-1) ** d
        for divisor in range(1, d):
            if d % divisor == 0:
                value, remainder = divmod(value, primitive[divisor])
                assert remainder == 0
        primitive[d] = value
    norms = {}
    for d in range(3, bound + 1):
        root = isqrt(primitive[d])
        assert root * root == primitive[d]
        norms[d] = root
    return norms


def monic_division(numerator, denominator):
    assert denominator[-1] == 1
    quotient = [0] * (len(numerator) - len(denominator) + 1)
    remaining = numerator.copy()
    for i in range(len(quotient)-1, -1, -1):
        leading = remaining[i + len(denominator) - 1]
        quotient[i] = leading
        for j, coefficient in enumerate(denominator):
            remaining[i + j] -= leading * coefficient
    assert not any(remaining)
    return quotient


def polynomial_norms(bound):
    phi = {}
    norms = {}
    for d in range(1, bound + 1):
        coefficients = [-1] + [0] * (d - 1) + [1]
        for divisor in range(1, d):
            if d % divisor == 0:
                coefficients = monic_division(coefficients, phi[divisor])
        phi[d] = coefficients
        if d < 3:
            continue
        half = (len(coefficients) - 1) // 2
        assert len(coefficients) == 2 * half + 1
        assert coefficients == coefficients[::-1]
        # At x=z+z^-1=-11, trace[j]=z^j+z^-j.
        trace = [2, -11]
        for j in range(2, half+1):
            trace.append(-11 * trace[-1] - trace[-2])
        value = coefficients[half] + sum(coefficients[half+j]*trace[j]
                                         for j in range(1,half+1))
        norms[d] = (-1) ** half * value
    return norms


def main():
    by_cycle = determinant_norms(43)
    by_polynomial = polynomial_norms(43)
    assert by_cycle == by_polynomial
    print("order norm floor_sqrt")
    for d, norm in by_polynomial.items():
        root = isqrt(norm)
        assert root*root < norm < (root+1)*(root+1)
        print(d,norm,root)


if __name__ == "__main__":
    main()
