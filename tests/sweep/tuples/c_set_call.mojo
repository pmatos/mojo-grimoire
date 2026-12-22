def f() -> Tuple[Int, Bool]:
    return (3, True)


def main():
    var a = 0
    var b = False
    a, b = f()
    print(a, b)
