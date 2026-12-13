def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def main():
    var xs: List[Int] = [1, 2]
    f(xs.copy())
    print(len(xs))
