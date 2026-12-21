def f(c: Bool) -> Optional[Int]:
    return None if c else 4


def main():
    print(f(True), f(False))
