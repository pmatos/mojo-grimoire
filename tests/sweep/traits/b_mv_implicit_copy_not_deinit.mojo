def use[T: Writable & ImplicitlyCopyable](var x: T):
    print(x)


def main():
    use(5)
