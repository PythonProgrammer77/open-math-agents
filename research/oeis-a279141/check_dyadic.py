"""Compare exact positive-quadrant Rule 137 snapshots at powers of two."""
import argparse


def verify(largest):
    if largest < 2 or largest & (largest - 1):
        raise ValueError("largest must be a power of two of at least 2")
    # An integer row is the bit mask of deviations from the uniform exterior.
    rows = [1]
    older = None
    for t in range(2 * largest + 1):
        if t >= 2 and t & (t - 1) == 0:
            if older is not None:
                shift = t // 2
                # For y > shift and x >= 0 both snapshots are exterior when
                # the second is read at x+shift. Their backgrounds agree.
                differences = [r ^ (rows[y] >> shift) for y, r in enumerate(older)]
                largest_x = max(d.bit_length() - 1 for d in differences)
                assert largest_x < 4, (shift, largest_x)
                print(f"T={shift}, rightmost disagreement x={largest_x}")
            older = rows.copy()
        if t == 2 * largest:
            break
        bg = -(t % 2)
        physical = [r ^ bg for r in rows] + [bg, bg]
        following = []
        for y in range(t + 2):
            p = physical[y]
            east = p >> 1
            west = (p << 1) | ((p >> 1) & 1)
            north, south = physical[y + 1], physical[abs(y - 1)]
            result = ((~p & ~(east | west | north | south)) |
                      (p & (east ^ west ^ north ^ south)))
            following.append(result ^ ~bg)
        rows = following


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("largest", type=int, nargs="?", default=2048)
    verify(parser.parse_args().largest)
