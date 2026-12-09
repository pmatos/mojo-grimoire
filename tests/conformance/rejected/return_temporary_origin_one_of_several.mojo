def pick2(ref a: Int, ref b: Int, first: Bool) -> ref [a, b] Int:
    if first:
        return a
    return b


def twice(ref y: Int) -> ref [y] Int:
    return pick2(1, y, True)


def main():
    var x = 1
    print(twice(x))
