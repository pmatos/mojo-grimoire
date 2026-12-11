def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def g(a: List[Int]) -> Int:
    return len(a)


def main():
    var xs: List[Int] = [1, 2]
    ref r = f(xs^)
    xs = [5, 6, 7]
    print(g(r))
