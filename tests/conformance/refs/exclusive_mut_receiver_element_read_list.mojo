@fieldwise_init
struct W(ImplicitlyCopyable):
    var n: Int

    def bump(mut self, xs: List[W]):
        self.n += len(xs)


def main():
    var xs: List[W] = [W(1), W(2)]
    xs[0].bump(xs)
    print(xs[0].n)
