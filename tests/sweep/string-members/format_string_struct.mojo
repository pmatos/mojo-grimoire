@fieldwise_init
struct P(Copyable):
    var x: Int

def main() raises:
    var t = String("{}")
    print(t.format(P(1)))
