@fieldwise_init
struct Error:
    var n: Int

def main():
    try:
        raise 1
    except e:
        print(e)
