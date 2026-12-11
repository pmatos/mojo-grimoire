def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def g(mut a: List[Int]):
    a.append(1)


def main():
    var xs: List[Int] = [1, 2]
    g(f(xs^))
    print(1)
