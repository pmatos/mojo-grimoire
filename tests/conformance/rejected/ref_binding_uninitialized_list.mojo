@fieldwise_init
struct S(ImplicitlyCopyable):
    var id: Int

def main():
    var xs: List[S]
    ref r = xs[0]
    print("end")
