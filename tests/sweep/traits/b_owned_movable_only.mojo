def use[T: Writable & Movable](var x: T):
    print(x)


def main():
    use(3)
