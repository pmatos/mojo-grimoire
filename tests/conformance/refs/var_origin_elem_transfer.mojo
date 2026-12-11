def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def main():
    var ys: List[List[Int]] = [[1], [2, 3]]
    ref r = f(ys[1]^)
    print(1)
