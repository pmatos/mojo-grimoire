def dup[T: ImplicitlyCopyable & Writable & Deinitable](x: T):
    var y = x
    print(y)


def main():
    dup(3)
