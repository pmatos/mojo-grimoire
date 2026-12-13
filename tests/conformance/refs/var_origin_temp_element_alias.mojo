@fieldwise_init
struct S(ImplicitlyCopyable):
    var x: Int

    def m(var self) -> ref [self] S:
        return self


def main():
    var xs: List[S] = [S(2)]
    ref r = xs[0].m()
    xs.append(S(3))
    ref u = r
    print(len(xs))
