def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def main():
    var xs: List[Int] = [1, 2]
    var b: Bool = 5
    print(len(f(xs^)))
