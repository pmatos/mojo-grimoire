def f(c: Bool) -> Optional[Int]:
    if c:
        return 3
    return None


def main():
    print(f(True), f(False))
