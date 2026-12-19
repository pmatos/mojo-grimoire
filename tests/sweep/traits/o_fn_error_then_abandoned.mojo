def h() -> Int:
    return q


def use[T: Writable](var x: T):
    print(x)


def main():
    use(1)
