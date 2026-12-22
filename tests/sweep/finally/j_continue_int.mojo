def main():
    for i in range(3):
        try:
            if i == 1:
                print("continue")
                continue
            print("on")
        finally:
            print("read", i)
        print("next")
    print("end")
