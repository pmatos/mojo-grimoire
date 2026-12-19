trait K:
    def bump(mut self):
        ...


def g[T: K](x: T):
    x.bump()


def main():
    print(1)
