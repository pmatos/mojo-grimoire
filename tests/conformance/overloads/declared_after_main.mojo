def main():
    var xs = List[Int]()
    xs.append(4)
    print(f(xs[0]), f(xs), f(True) + f(1))


def f(k: Int) -> Int:
    return k


def f(k: List[Int]) -> Int:
    return len(k)


def f(k: Bool) -> Int:
    return 10
