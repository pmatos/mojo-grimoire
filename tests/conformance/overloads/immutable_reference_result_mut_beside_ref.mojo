def g(x: List[Int]) -> ref[x] List[Int]:
    return x


def f(mut k: List[Int]) -> Int:
    return 1


def f(ref k: List[Int]) -> Int:
    return 2


def main():
    var a: List[Int] = [1]
    print(f(g(a)))
