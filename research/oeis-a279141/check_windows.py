"""Reproduce two finite counterexamples to a local scaling law for Rule 137."""


def stages(steps):
    width = steps + 5
    mask = (1 << width) - 1
    rows = [1] + [0] * (width - 1)
    history = [rows]
    for t in range(steps):
        outside = mask if t % 2 else 0
        next_rows = []
        for y, center in enumerate(rows):
            east = (center >> 1) | ((outside & 1) << (width - 1))
            west = ((center << 1) | ((center >> 1) & 1)) & mask
            north = rows[y + 1] if y + 1 < width else outside
            south = rows[abs(y - 1)]
            empty = ~(east | west | north | south)
            odd = east ^ west ^ north ^ south
            next_rows.append(((~center & empty) | (center & odd)) & mask)
        rows = next_rows
        history.append(rows)
    return history


def value(history, t, u, v):
    x, y = u + v, u - v
    return (history[t][abs(y)] >> abs(x)) & 1


def check(history, times, center, radius, offset):
    first, second = times
    u, v = center
    for j in (0, 1):
        for du in range(-radius, radius + 1):
            for dv in range(-radius, radius + 1):
                assert value(history, first + j, u + du, v + dv) == value(
                    history, second + j, u + du, v + dv
                )
    x, y = 2 * u + offset[0], 2 * v + offset[1]
    outputs = tuple(value(history, 2 * t, x, y) for t in times)
    assert outputs == (1, 0)
    print(f"Radius {radius}, coarse times {times}, refined cell {(x, y)}, values {outputs}")


if __name__ == "__main__":
    data = stages(280)
    check(data, (47, 71), (9, 3), 3, (1, 0))
    check(data, (116, 140), (20, 10), 8, (1, 1))
