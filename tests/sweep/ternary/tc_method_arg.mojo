struct G:
    def __init__(out self):
        pass

    def m(self, x: Float64):
        print(x)


def main():
    var c = True
    G().m(1 if c else 2.5)
