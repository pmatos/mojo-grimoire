def f(c: Bool) -> Optional[Int]:
    return 1 if c else None


def main():
    print(f(True), f(False))
