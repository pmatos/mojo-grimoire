@fieldwise_init
struct P(ImplicitlyCopyable):
    var a: Int
    var b: Int


def main():
    var o: Optional[P] = P(1, 2)
    o.value().b = 7
    print(o.value().a, o.value().b)
