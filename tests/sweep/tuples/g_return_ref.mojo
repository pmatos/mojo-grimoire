def first(ref t: Tuple[Int, Int]) -> ref[t] Int:
    return t[0]


def main():
    var t = (1, 2)
    first(t) = 8
    print(t)
