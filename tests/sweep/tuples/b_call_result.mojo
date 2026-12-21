def f() -> Tuple[Int, Bool]:
    return (3, True)


def main():
    print(f()[0], f()[1])
