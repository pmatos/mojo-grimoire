def dup[T: Copyable & Writable](x: T) -> T:
    return x.copy()


def main():
    print(dup(3))
