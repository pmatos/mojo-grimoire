def f[A: Copyable & Deinitable & ImplicitlyCopyable](x: A) -> Optional[A]:
    return x


def main():
    print(f(3))
