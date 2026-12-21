def f[A: ImplicitlyCopyable & Deinitable, B: ImplicitlyCopyable & Deinitable](a: A, b: B) -> Tuple[B, A]:
    return (b, a)


def main():
    print(f(1, True))
