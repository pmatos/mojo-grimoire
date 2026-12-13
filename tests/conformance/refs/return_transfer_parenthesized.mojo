def f(mut a: List[Int]) -> ref [a] List[Int]:
    return (a^)


def main():
    var x: List[Int] = [1]
    print(len(f(x)))
