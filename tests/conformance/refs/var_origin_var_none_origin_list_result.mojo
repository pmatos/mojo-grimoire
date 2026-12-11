def f(var a: List[Int]) -> ref [a] Int:
    return a[0]


def main():
    var xs: List[Int] = [1]
    print(f(xs^))
