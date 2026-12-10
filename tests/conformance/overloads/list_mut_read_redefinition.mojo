def f(mut xs: List[Int]) -> Int:
    xs.append(1)
    return 1


def f(xs: List[Int]) -> Int:
    return 2


def g(xs: List[Int]) -> Int:
    return f(xs)


def main():
    var xs = List[Int]()
    print(f(xs), len(xs), g(xs))
