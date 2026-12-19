def use[T: Writable](var x: T):
    print(x)


def main():
    use(3)
