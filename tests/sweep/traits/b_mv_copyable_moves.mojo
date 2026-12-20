def same[T: Copyable & Writable](var x: T) -> T:
    return x^


def main():
    print(same(5))
