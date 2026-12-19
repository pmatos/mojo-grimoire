def dup[T: ImplicitlyCopyable & Writable](x: T):
    var y = x
    print(y)


def main():
    dup(3)
