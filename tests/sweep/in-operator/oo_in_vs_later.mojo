from std.collections import Set


def two(a: Bool, b: Int): print(a, b)


def g(mut s: Set[Int]) -> Int:
    s.add(5)
    return 1


def main():
    var s = {1}
    two(5 in s, g(s))
