def crossed(values: List[Int], limit: Int) -> Tuple[Int, Bool]:
    var i = 0
    while i < len(values):
        if values[i] > limit:
            return (i, True)
        i += 1
    return (len(values), False)


def main():
    var levels: List[Int] = [5, 6, 8]
    var first = crossed(levels, 5)
    var next = crossed(levels, 8)
    print(first[0], first[1])
    print(next[0], next[1])
