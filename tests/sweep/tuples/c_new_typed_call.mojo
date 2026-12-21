def f() -> Tuple[Int, Int]:
    return (1, 2)


def main():
    var a, b: Tuple[Int, Int] = f()
    print(a, b)
