def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def g(a: List[Int]) -> Int:
    return len(a)


def main():
    var xs: List[Int] = [1, 2]
    print(g(f(xs^)))
