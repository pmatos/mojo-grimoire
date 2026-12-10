def f(k: Int) -> Int:
    return 1


def f(k: Bool) -> Int:
    return 2


def g(k: Int) -> Int:
    return 3


def main():
    var xs = List[Int]()
    xs.append(f(True))
    xs.append(g(f(1)))
    print(xs[0], xs[1])
