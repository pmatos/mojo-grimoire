def same[T: ImplicitlyCopyable & Writable](var x: T) -> T:
    return x^


def main():
    print(same(5))
