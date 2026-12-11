def f(a: List[Int]) -> ref [a] List[Int]:
    return a.copy()


def main():
    var xs: List[Int] = [1]
    print(len(f(xs)))
