def dup[T: Copyable](x: T) -> T:
    return x.copy()


def main():
    print(dup(3))
