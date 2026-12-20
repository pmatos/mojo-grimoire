def use[T: Writable & Movable](var x: T, var y: T):
    x = y^
    print(1)


def main():
    use(5, 6)
