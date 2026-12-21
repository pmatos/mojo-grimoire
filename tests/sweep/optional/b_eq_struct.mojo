@fieldwise_init
struct P(ImplicitlyCopyable):
    var a: Int
    var b: Int


def main():
    var o: Optional[P] = P(1, 2)
    print(o == o)
