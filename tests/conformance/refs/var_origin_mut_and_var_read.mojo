def f(mut a: List[Int], var b: List[Int]) -> ref [a, b] List[Int]:
    return a


def main():
    var xs: List[Int] = [1]
    var ys: List[Int] = [1, 2]
    print(len(f(xs, ys^)))
