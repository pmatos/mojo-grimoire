def main():
    var x: Int
    for i in range(2):
        try:
            if i == 0:
                break
            x = 2
        finally:
            print("read", x)
    print("end")
