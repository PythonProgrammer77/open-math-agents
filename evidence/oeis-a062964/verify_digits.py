"""Prove finite digit agreement from Arb's enclosure of pi and an integer scan."""
import hashlib
import json
import sys
from flint import arb, ctx
import flint


def verify(count):
    if count < 1:
        raise ValueError('A positive number of positions is required')
    width = 16
    limit = 16**width
    places = count + width
    ctx.prec = 4 * places + 80
    scaled_pi = arb.pi() * arb((1, 4 * places))
    integer = scaled_pi.floor().unique_fmpz()
    if integer is None:
        raise ArithmeticError('The rigorous interval does not determine the final hexadecimal digit')
    hexadecimal = integer.str(base=16)
    if len(hexadecimal) != places + 1 or hexadecimal[0] != '3':
        raise ArithmeticError('Unexpected number of hexadecimal positions')

    def window(n):
        return int(hexadecimal[n+1:n+1+width], 16)

    # If n >= 256 and the next four digits include a nonzero one,
    # n^2 times the fractional part is at least 256^2 / 16^4 = 1.
    candidates = list(range(1, min(count+1, 256)))
    start = 257
    while True:
        at = hexadecimal.find('0000', start, count+5)
        if at < 0:
            break
        assert 256 <= at-1 <= count
        candidates.append(at-1)
        start = at + 1       # Overlapping zero blocks give distinct candidates.

    scaled_windows = sorted((n*n*window(n), n) for n in candidates)
    minimum, position = scaled_windows[0]
    if 4 * minimum < limit:
        raise ArithmeticError(f'The uniform 1/(4 n²) test was inconclusive at position {position}')
    # Check the minimizer of the actual fractional parts as well, with the cut digits rounded up.
    upper_at_min = minimum + position*position
    assert upper_at_min < limit
    if len(scaled_windows) > 1:
        assert upper_at_min < scaled_windows[1][0]
    return {
        'positions_checked': count,
        'certified_hexadecimal_places': places,
        'arb_precision_bits': ctx.prec,
        'python_flint': flint.__version__,
        'hex_prefix_including_integer': hexadecimal[:33],
        'sha256_of_lowercase_hex_including_integer': hashlib.sha256(hexadecimal.encode('ascii')).hexdigest(),
        'explicit_windows_checked': len(candidates),
        'minimum_position': position,
        'minimum_lower_numerator': minimum,
        'minimum_upper_numerator': upper_at_min,
        'denominator': limit,
    }


if __name__ == '__main__':
    print(json.dumps(verify(int(sys.argv[1])), indent=2))
