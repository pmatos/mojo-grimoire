def use[T: Writable & Deinitable](var x: T):
    print(x)


def main():
    use(3)
