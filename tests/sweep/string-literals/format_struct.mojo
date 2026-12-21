@fieldwise_init
struct P(Copyable):
    var x: Int

def main():
    print("{}".format(P(1)))
