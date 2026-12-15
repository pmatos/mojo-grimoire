@fieldwise_init
struct Error:
    var n: Int

def main():
    var x = Error(3)
    print(x)
