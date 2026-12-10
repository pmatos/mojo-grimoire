def f(var xs: List[Int]) -> Int:
    return 1


def f(xs: List[Int]) -> Int:
    return 2


def main():
    var xs = List[Int]()
    print(f(xs), f(xs.copy()), f(List[Int]()))
