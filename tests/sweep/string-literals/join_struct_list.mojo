@fieldwise_init
struct P(Copyable):
    var x: Int

def main():
    print(",".join([P(1), P(2)]))
