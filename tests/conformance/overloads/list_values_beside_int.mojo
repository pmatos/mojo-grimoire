def f(k: List[Int]) -> Int:
    return 1


def f(k: Int) -> Int:
    return 2


def main():
    var xs: List[Int] = [1, 2]
    print(f(xs), f(List[Int]()))
