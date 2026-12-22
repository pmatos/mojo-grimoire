def gen[T: ImplicitlyCopyable](t: T):
    print("gen")


def main():
    gen(1)
