@fieldwise_init
struct P(Copyable):
    var x: Int

    def get(self) -> Int:
        return self.x


def main():
    var p = P(3)
    print(p.get())


struct S:
    """The last struct of the file: a body of its docstring alone."""
